-- Prove2me | Theorems.hex_24.hex_65.Thm_GlobalTheory_TrFin_acts_zero
-- name    : GlobalTheory.TrFin.acts_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:56:05.410426+00:00
-- url     : https://prove2.me/theorems/2465bf35-0e16-5afe-a605-a23887e4c8e5
-- title:
--   Tr Fin: acts zero
-- statement:
--   The Tr Fin construction uses the acts zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSchwartzPairingSymmetric.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSchwartzPairingSymmetric.lean#L19-L23

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_0a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchFiniteSetVacuum
import Definitions.hex_75.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFiniteAdeleLocalApproximationStatement
import Definitions.hex_12.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFiniteLocalApproxThetaStatement
import Definitions.hex_5c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalActionAtSpecialPlaceStatement
import Definitions.hex_0e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSchwartzPairingSymmetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.TrFin

theorem GlobalTheory.TrFin.acts_zero {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (v : Pl F)
    (T : Module.End ℂ ((κ → AF F) → ℂ)) : Acts (evFin F v) T (0 : (κ → Fv F v) → ℂ) 0 := by sorry
