-- Prove2me | Theorems.hex_18.hex_6a.Thm_GlobalTheory_FockOmega_gramAt_inv
-- name    : GlobalTheory.FockOmega.gramAt_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:25:20.496405+00:00
-- url     : https://prove2.me/theorems/186aec78-7528-5041-a41d-66f31c728d0f
-- title:
--   Fock Omega: gram At inv
-- statement:
--   The Fock Omega construction uses the gram At inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplecticFormFockMatrixEqNegSumImRealPlaces.lean#L34-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplecticFormFockMatrixEqNegSumImRealPlaces.lean#L34-L46

import Mathlib
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPoint
import Definitions.hex_e7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCreationPreservesFockVectorsTwoFrames
import Definitions.hex_6f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockRealPointTransportContinuousIntegral
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Definitions.hex_da.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticFormFockMatrixEqNegSumImRealPlaces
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
open GlobalTheory GlobalTheory.FockOmega
variable {D : D7}
open GlobalTheory.FockTransport

theorem GlobalTheory.FockOmega.gramAt_inv {V : HSp D} (A : GlobalTheory.ChainFr.Fr V) (τ : D.what₂.Tau) :
    (gramAt D V τ)⁻¹ = (A.fr τ)⁻¹ * Formalism.REAL.Jm (A.ε τ) * ((A.fr τ)⁻¹)ᴴ := by sorry
