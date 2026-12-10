-- Prove2me | Theorems.hex_32.hex_fa.Thm_GlobalTheory_CoefSupp_dot_left
-- name    : GlobalTheory.CoefSupp.dot_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T01:08:37.288375+00:00
-- url     : https://prove2.me/theorems/32fa3ceb-79a0-5712-a316-ef868de44e75
-- title:
--   Coef Supp: dot left
-- statement:
--   The Coef Supp construction uses the dot left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactSupportPartialFourierIntegral.lean#L38-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactSupportPartialFourierIntegral.lean#L38-L48

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFixedBySmallHeisenbergLattice
import Definitions.hex_97.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAnnihilatorOpenSubgroupFiniteAdeles
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_87.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSupportPartialFourierIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
open IsDedekindDomain
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.CoefSupp
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.CoefSupp.dot_left (a : κ → Af F) (z : κ → AF F) :
    (fun i => pairA F 0 (a i)) ⬝ᵥ z = pairA F 0 ((fun i => (z i).2) ⬝ᵥ a) := by sorry
