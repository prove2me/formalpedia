-- Prove2me | solution 1 for Formalism.L2.Col.exists_adelic_point_of_local_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T18:41:31.97874+00:00
-- url     : https://prove2.me/submissions/c17c1e81-3400-4cf5-9ef9-3c2f20b3d994

import Definitions.hex_e6.hex_f8.Def_Formalism_LocalToGlobal_Columns_TwQDefs
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_41.hex_14.Def_Formalism_LocalToGlobal_Columns_TwQSurj
import Theorems.hex_6d.hex_7c.Thm_Formalism_L2_Col_qdf_at_put_ne
import Theorems.hex_72.hex_17.Thm_Formalism_L2_Col_qdf_at_put_self
import Theorems.hex_db.hex_17.Thm_Formalism_L2_Col_qdf_inv_mem_UPts
import Theorems.hex_1b.hex_db.Thm_Formalism_L2_Col_qdf_inv_mem_stab
import Theorems.hex_d8.hex_bf.Thm_Formalism_L2_Col_decoOf_ptOf
import Theorems.hex_41.hex_b1.Thm_Formalism_L2_Col_put_mem_kOne_of_not_over
import Theorems.hex_dc.hex_f7.Thm_Formalism_L2_Col_rll_put_mem_UAd
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP underPl St)
open Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {K : Type} [Field K] {Θ : LevQFam E K n Q}
namespace Formalism.L2.Col
theorem _root_.solution (hS : DecoPtSurj hc n ST SG) (hQ : QOff (F := F) ST SG Q) (q : QLoc hc n Q Θ) (hF : FrLat ST SG q) (hL : QLift q)
    (p : DecoF E n ST SG Q) (S : Finset Q) :
    ∃ x : UAd hc n, decoOf ST SG (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = p.deco ∧
      ∀ P ∈ S, (bc (q.phi P) (qGL n (p.fr P)))⁻¹ * q.at P x ∈ q.U P := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨ptOf hc n ST SG p.deco, decoOf_ptOf hc n ST SG hS p.deco, fun P hP => absurd hP (Finset.notMem_empty P)⟩
  | insert P S hPS ih =>
    obtain ⟨x, hx, hxS⟩ := ih
    obtain ⟨κ, hκU, hκS, hκ⟩ := hL P _ (hF x p hx P)
    have hput : rll_put n (qv F P.1) κ⁻¹ ∈ K1 hc n ST SG :=
      put_mem_kOne_of_not_over ST SG (fun P' hP' => hQ.off P P' (Or.inl hP'))
        (fun P' hP' => hQ.off P P' (Or.inr hP'))
        (rll_put_mem_UAd hc n (qv F P.1) (qdf_inv_mem_UPts hκU)) (qdf_inv_mem_stab hκS)
    have hputU : rll_put n (qv F P.1) κ⁻¹ ∈ UAd hc n := rll_put_mem_UAd hc n (qv F P.1) (qdf_inv_mem_UPts hκU)
    refine ⟨x * ⟨_, hputU⟩, ?_, ?_⟩
    · show decoOf ST SG ((x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) * rll_put n (qv F P.1) κ⁻¹) = _
      rw [decoration_mul_principal hc n ST SG _ hput, hx]
    · intro P' hP'
      show (bc (q.phi P') (qGL n (p.fr P')))⁻¹ * q.at P' ((x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) * rll_put n (qv F P.1) κ⁻¹) ∈ q.U P'
      rcases Finset.mem_insert.1 hP' with rfl | hP'
      · rw [qdf_at_put_self, map_inv, hκ, ← mul_assoc, mul_inv_cancel]
        exact one_mem _
      · have hne : qv F P'.1 ≠ qv F P.1 := fun h => hPS (hQ.inj P' P h ▸ hP')
        rw [qdf_at_put_ne q P' _ _ hne]
        exact hxS P' hP'
end Formalism.L2.Col
