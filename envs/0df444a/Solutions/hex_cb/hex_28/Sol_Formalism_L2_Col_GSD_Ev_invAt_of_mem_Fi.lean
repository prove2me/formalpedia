-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Ev.invAt_of_mem_Fi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T06:38:22.756408+00:00
-- url     : https://prove2.me/submissions/49f18429-de1e-4a84-9900-5a6142f22ee5

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_61.hex_14.Thm_Formalism_L2_Col_LinOn_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
open Formalism.L2.Col.GSD Formalism.L2.Col.GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)
namespace Formalism.L2.Col.GSD.Ev
theorem _root_.solution {F : S.Cl → E.Y → ℂ} (hF : F ∈ E.Fi) : E.InvAt F := by
  unfold Fi at hF
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, rfl⟩ := hx
    intro c
    refine ⟨Submodule.subset_span ⟨_, rfl⟩, fun γ hγ => ?_⟩
    rw [emb_apply, E.tr_ev, ← φ.2 γ, MulAction.mem_stabilizer_iff.1 hγ]
  | zero => exact fun c => ⟨zero_mem _, fun γ _ => map_zero _⟩
  | add x y _ _ hx hy =>
    exact fun c => ⟨add_mem (hx c).1 (hy c).1, fun γ hγ => by
      rw [Pi.add_apply, map_add, (hx c).2 γ hγ, (hy c).2 γ hγ]⟩
  | smul a x _ hx =>
    exact fun c => ⟨Submodule.smul_mem _ _ (hx c).1, fun γ hγ => by
      rw [Pi.smul_apply, map_smul, (hx c).2 γ hγ]⟩
end Formalism.L2.Col.GSD.Ev
