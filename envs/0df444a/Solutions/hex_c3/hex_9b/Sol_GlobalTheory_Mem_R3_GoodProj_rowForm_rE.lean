-- Prove2me | solution 1 for GlobalTheory.Mem.R3.GoodProj.rowForm_rE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:28:00.787351+00:00
-- url     : https://prove2.me/submissions/657b7991-feca-4837-a069-b600626d2747

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_6a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MapOpOfKForm
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_2b.hex_68.Thm_Formalism_L2_DIV_PsiPPTie_lvl
import Theorems.hex_75.hex_80.Thm_Formalism_L2_DIV_action_matrix_spec
import Theorems.hex_50.hex_c1.Thm_Formalism_L2_DIV_idempotent_spec
import Theorems.hex_39.hex_88.Thm_Formalism_L2_DIV_level_operator_spec
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.GoodProj
namespace GlobalTheory.Mem.R3.GoodProj
theorem _root_.solution {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {s : ℕ}
    (ok : A.fam.Ok s) (P : Subgroup G) (ψ : P →* D.what₂.LLˣ) (t : T) (x : Fin (rDim D A P ψ t) → D.what₂.LL) :
    rowForm A P ψ t ((rE D A P ψ t).mulVec x) =
      (A.MtildeCSD t).gaOp (A.leftGroupActionRight t) (idemOf A.X) (rowForm A P ψ t x) := by
  have hc := (idempotent_spec _ A.v0 ok.conj G A.X ok.irr).2
  have h1 := (level_operator_spec _ A.v0 ok.conj (A.fam.R t).S ((ok.what₂ t).hpos A.v0) G (A.fam.R t).r (ok.what₂ t).act
    (A.fam.lvl P ψ).P (A.fam.lvl P ψ).ψ (idemOf A.X) (hc _).symm).1
  unfold rowForm rE
  change _ = (A.fam.R t).S.gaOp (A.fam.R t).r (idemOf A.X) _
  rw [Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, CSD.gaMat, Matrix.sum_mulVec, map_sum]
  rw [CSD.gaOp]
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.smul_mulVec, map_smul]
  exact congrArg _ (Subtype.ext (action_matrix_spec _ (A.fam.R t).S G (A.fam.R t).r g _))
end GlobalTheory.Mem.R3.GoodProj
