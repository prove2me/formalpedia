-- Prove2me | solution 1 for Formalism.L2.Col.tud_dn_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T06:07:46.733016+00:00
-- url     : https://prove2.me/submissions/04147ae4-0363-40bb-9cde-64fcaa7eeaf5

import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_04.hex_d2.Def_Formalism_LocalToGlobal_Columns_TiedUpDnB
import Theorems.hex_99.hex_83.Thm_Formalism_L2_Col_tud_lat_move
import Theorems.hex_3e.hex_45.Thm_Formalism_L2_Col_DecoSet_dnL_val
import Theorems.hex_87.hex_c2.Thm_Formalism_L2_Col_Deco_Ok_locP_Lsh
import Theorems.hex_09.hex_99.Thm_Formalism_L2_Col_Deco_Ok_locP_LshKer_self
import Theorems.hex_00.hex_f0.Thm_Formalism_L2_Col_tud_locP_L
import Theorems.hex_9e.hex_d5.Thm_Formalism_L2_Col_tud_sameOff_dn
import Theorems.hex_ba.hex_b5.Thm_Formalism_L2_Col_updn_move


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
open Formalism.L2.DIV (Pl)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution (hS : DecoPtSurj hc n ST SG) (c₀ : DiaG E ST) {v : HeightOneSpectrum (𝓞 F)} (d d' : DecoSet E n ST SG)
    (P : ST) (hov : IsOver v P.1) (hP : MoveHyp ST SG P) {a : 𝓞 E} (ha : SepElt ST a)
    (g : Module.Dual (𝓞 E ⧸ P.1.asIdeal) (d.lk P)) (hg : g ≠ 0) (g₀ : UF E n × H) (hg₀ : g₀ • d' = d.dnL P g) :
    ∃ (γ : URat hc n) (η : UAd hc n) (κ : levU hc n ST SG H), ratHom hc n γ = g₀.1 ∧ levRed hc n ST SG H κ = g₀.2 ∧
      (∀ v', v' ≠ v → bc (prV (E := E) v') (η : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1) ∧
      bc (iA F E) (γ : GL (Fin n) E) * (ptOfD hc n ST SG c₀ d' : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) =
        (ptOfD hc n ST SG c₀ d : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) * η * κ ∧
      localization₂ P.1.asIdeal (Formalism.L2.Forms.mulLat ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) d'.1.Lsh) = localization₂ P.1.asIdeal d.1.L ∧
      ∀ y, d'.1.f P y = modP.ext P.1 (d.1.kerAt P) g (((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ y) := by
  classical
  have hd₁ := d.dnL_val P hP hg
  have hSO := tud_sameOff_dn hc d P hP hg hov
  obtain ⟨γ, η, κ, hγ, hκ, hη, e⟩ := updn_move hc n ST SG H hS c₀ v d (d.dnL P g) d' hSO g₀ hg₀
  obtain ⟨-, hLs, hf⟩ := tud_lat_move hc n ST SG H γ g₀ hγ d' _ hg₀ P
  refine ⟨γ, η, κ, hγ, hκ, hη, e, ?_, fun y => ?_⟩
  · rw [hLs, (d.dnL P g).2.locP_Lsh ha P, show (d.dnL P g).1.N = d.1.dnN P from congrArg Deco.N hd₁,
      (d.2.dnN_spec P hP.ne).2.2.2, ← d.2.locP_LshKer_self ha P, tud_locP_L ha]
  · rw [hf y, hd₁]
    show Function.update d.1.f P _ P _ = _
    rw [Function.update_self]
end Formalism.L2.Col
