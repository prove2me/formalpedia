-- Prove2me | solution 2 for DimdPolyLEAN.coeff_ofPkappa
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:31:35.751485+00:00
-- url     : https://prove2.me/submissions/efa9f29d-40f1-4f80-bf33-56640e0e9e15

module
public import Definitions.hex_f4.hex_fd.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_ImportedAnalyticInputs
public import Definitions.hex_33.hex_00.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermite1Dimd_Definitions
public import Definitions.hex_85.hex_ef.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermite1Dimd_ImportedAnalyticInputs
public import Definitions.hex_23.hex_25.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermite1Dimd_ProductBasisAndAnnuli
public import Definitions.hex_8e.hex_0a.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermitek_TrueLevelBasis
public import Mathlib.Tactic.NormNum.Parity
public import Definitions.hex_9b.hex_7b.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_TensorBasis
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
noncomputable section
open DimdPolyLEAN
theorem solution
    {d : Nat} (hd : 0 < d) (kappa : MultiIndex d) (F : Pkappa d kappa) (alpha : Idx d) :
    coeffSkappa (ofPkappa kappa F) alpha = coeffPkappa F alpha := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
