-- Prove2me | solution 3 for UpperTheory.V.WeylC.fac_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:58.783484+00:00
-- url     : https://prove2.me/submissions/ab26fd0e-fb57-40a8-ae10-d1a4deef819a

import Mathlib
import Definitions.hex_36.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_IsRegConj
import Definitions.hex_d2.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_IsTop
import Definitions.hex_6a.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_FacApply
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
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh Topology
open UpperTheory UpperTheory.V UpperTheory.V.WeylC
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
omit [NumberField E]
theorem solution (P : Weyl.Pre a) (N : ℕ) (τ : E →+* ℂ) (y : GL (Fin a) (Cinf E)) (i j : Fin P.d) :
    fac P N τ y i j = (coord τ y.val.det)⁻¹ ^ N * P.mat (y.val.map (coord τ)) i j := by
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
  | (try unfold fac; try unfold coord; try unfold y.val.det; first | rfl | simp_all | ring | omega | grind | aesop)
