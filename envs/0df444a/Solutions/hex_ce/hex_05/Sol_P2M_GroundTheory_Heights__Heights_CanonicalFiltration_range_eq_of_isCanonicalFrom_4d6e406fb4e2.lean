-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CanonicalFiltration_range_eq_of_isCanonicalFrom_4d6e406fb4e2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:42:47.265165+00:00
-- url     : https://prove2.me/submissions/dc600b0a-19cb-4814-bb48-fd26debe12ef

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
import Theorems.hex_0a.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_IsCanonicalFrom_tail_0af7f3d28230
import Theorems.hex_03.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_IsCanonicalFrom_relSlope_le_5a60fa0cfb06

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.CanonicalFiltration
variable {K : Type} [Field K] [NumberField K] (E : HermitianBundle.{0} K)
namespace GroundTheory.Heights₂.Heights.CanonicalFiltration
theorem _root_.solution (hsub : DegreeSupInf.Statement) (F : Submodule (𝓞 K) E.carrier) :
    ∀ {m m' : ℕ} {f : Fin (m + 1) → Submodule (𝓞 K) E.carrier}
      {f' : Fin (m' + 1) → Submodule (𝓞 K) E.carrier},
      IsCanonicalFrom E F f → IsCanonicalFrom E F f' → Set.range f = Set.range f' := by
  induction F using WellFoundedGT.induction with
  | ind F ih =>
  intro m m' f f' hf hf'
  have hone : ∀ i : Fin (0 + 1), i = 0 := fun i ↦ Fin.ext (by rw [Fin.val_zero]; have := i.isLt; omega)
  rcases m with _ | k <;> rcases m' with _ | k'
  · have : f = f' := funext fun i ↦ by rw [hone i, hf.bot, hf'.bot]
    rw [this]
  · have hFt : F = ⊤ := by rw [← hf.bot]; exact hf.top
    have := hf'.strictMono (Fin.succ_pos (0 : Fin (k' + 1)))
    rw [hf'.bot, hFt] at this
    exact absurd this not_top_lt
  · have hFt : F = ⊤ := by rw [← hf'.bot]; exact hf'.top
    have := hf.strictMono (Fin.succ_pos (0 : Fin (k + 1)))
    rw [hf.bot, hFt] at this
    exact absurd this not_top_lt
  · have h01 : ∀ n : ℕ, (0 : Fin (n + 2)) < 1 := fun n ↦ by
      rw [Fin.lt_def, Fin.val_zero, Fin.val_one]
      omega
    have hF1 : F < f 1 := hf.bot ▸ hf.strictMono (h01 k)
    have hF1' : F < f' 1 := hf'.bot ▸ hf'.strictMono (h01 k')
    have a := hf.relSlope_le E hsub hF1'
    have b := hf'.relSlope_le E hsub hF1
    have heq : f 1 = f' 1 :=
      le_antisymm (b.2 (le_antisymm b.1 a.1)) (a.2 (le_antisymm a.1 b.1))
    have ht := ih (f 1) hF1 hf.tail (by rw [heq]; exact hf'.tail)
    rw [← Fin.cons_self_tail f, ← Fin.cons_self_tail f', Fin.range_cons, Fin.range_cons, ht, hf.bot,
      hf'.bot]
end GroundTheory.Heights₂.Heights.CanonicalFiltration
