-- Prove2me | solution 3 for PositivityTheory.Rg.BcB.G3.ClsNormP.units_map_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:06.380574+00:00
-- url     : https://prove2.me/submissions/f6d90bc7-fa62-433c-8af9-62c0330ed123

import Definitions.hex_cd.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_TensorCompl
import Definitions.hex_9a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormDetUnitAndTwist
import Definitions.hex_9e.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_PClsNorm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G3 PositivityTheory.Rg.BcB.G3.ClsNormP
theorem solution {k : Type} [Field k] {n : ℕ} {B : Type} [CommRing B]
    (ρ : B →+* Matrix (Fin n) (Fin n) k) (t : Bˣ) : (Units.map ρ.toMonoidHom t).val = ρ t := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Units.map; try unfold toMonoidHom; try unfold val; first | rfl | simp_all | ring | omega | grind | aesop)
