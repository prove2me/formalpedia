-- Prove2me | Theorems.hex_44.hex_3a.Thm_GlobalTheory_ArchFactorFin_heisA_pt
-- name    : GlobalTheory.ArchFactorFin.heisA_pt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:03:16.276489+00:00
-- url     : https://prove2.me/theorems/443ac598-16a0-565a-a5eb-91cd512bca3b
-- title:
--   Arch Factor Fin: heis A pt
-- statement:
--   The Arch Factor Fin construction uses the heis A pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzInfinitePlaceApprox.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzInfinitePlaceApprox.lean#L49-L52

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DixmierCommutantScalar
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_7d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergPreservesSchwartzBruhatStatement
import Definitions.hex_19.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankSchwartzBruhatLeAleph0Statement
import Definitions.hex_26.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterNontrivialAtFinitePlaceStatement
import Definitions.hex_3a.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFiniteAdelicIrreducibleStatement
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzInfinitePlaceApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Filter Topology
open GlobalTheory.FinHeis
open scoped Classical Matrix
open GlobalTheory GlobalTheory.ArchFactorFin
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ArchFactorFin.heisA_pt (ψ : AddChar (AF F) ℂ) (a b : κ → Af F) (Φ : (κ → AF F) → ℂ) (y : κ → mixedEmbedding.mixedSpace F)
    (z : κ → Af F) : heisA F ψ a b Φ (pt F y z) = heisFin F ψ a b (fun z => Φ (pt F y z)) z := by sorry
