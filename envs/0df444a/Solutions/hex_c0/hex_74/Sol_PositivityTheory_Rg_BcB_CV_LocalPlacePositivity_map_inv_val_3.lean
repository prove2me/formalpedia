-- Prove2me | solution 3 for PositivityTheory.Rg.BcB.CV.LocalPlacePositivity.map_inv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:49:36.454575+00:00
-- url     : https://prove2.me/submissions/3f9170b4-3610-420d-b745-75bad2b85187

import Definitions.hex_d4.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_OneVanish
import Definitions.hex_e3.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_CVEmbInfSelf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV PositivityTheory.Rg.BcB.CV.LocalPlacePositivity
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem solution {R : Type} [CommRing R] (f : Ad E →+* R) (x : GA E n) :
    ((x⁻¹ : GA E n).val).map f = ((GeneralLinearGroup.map f x)⁻¹ : GL (Fin n) R).val := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
