-- Prove2me | Theorems.hex_33.hex_81.Thm_P2M_GlobalTheory_FockTransl_Jet_cplxO_sum__9db9e15ff2ab
-- name    : P2M_GlobalTheory_FockTransl_Jet_cplxO_sum__9db9e15ff2ab
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:42:03.171024+00:00
-- url     : https://prove2.me/theorems/3381b2bb-66bc-5bdf-a02f-afae38e2a898
-- title:
--   P2 M Global Theory Fock Transl Jet cplx O sum  9db9e15ff2ab: P2 M Global Theory Fock Transl Jet cplx O sum  9db9e15ff2ab
-- statement:
--   The P2 M Global Theory Fock Transl Jet cplx O sum  9db9e15ff2ab construction uses the P2 M Global Theory Fock Transl Jet cplx O sum  9db9e15ff2ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockCreationOperatorMultiplierAntilinear.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockCreationOperatorMultiplierAntilinear.lean#L50-L53

import Definitions.hex_2a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamF
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefinite
import Definitions.hex_68.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieAlgebrasAtPlaceActFockVectorsByFockOperators
import Definitions.hex_c8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCreationOperatorMultiplierAntilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
noncomputable section
open GlobalTheory GlobalTheory.FockTransl GlobalTheory.FockTransl.Jet
open Complex
variable {D : D7}

theorem P2M_GlobalTheory_FockTransl_Jet_cplxO_sum__9db9e15ff2ab {m n p q : ℕ} (s : Matrix (Fin n) (Fin n) ℂ) (t : Matrix (Fin m) (Fin m) ℂ)
    (x : Fin p → Fin q → Matrix (Fin m) (Fin n) ℂ) :
    cplxO s t (∑ i, ∑ j, x i j) = ∑ i, ∑ j, cplxO s t (x i j) := by sorry

alias «GlobalTheory».«FockTransl».«Jet».«cplxO_sum'» := P2M_GlobalTheory_FockTransl_Jet_cplxO_sum__9db9e15ff2ab
