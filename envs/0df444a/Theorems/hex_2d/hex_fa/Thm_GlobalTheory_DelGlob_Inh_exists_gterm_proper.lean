-- Prove2me | Theorems.hex_2d.hex_fa.Thm_GlobalTheory_DelGlob_Inh_exists_gterm_proper
-- name    : GlobalTheory.DelGlob.Inh.exists_gterm_proper
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:52:20.642788+00:00
-- url     : https://prove2.me/theorems/2dfa1790-9f1d-536a-b278-8198f909f335
-- title:
--   Inh: exists gterm proper
-- statement:
--   The Inh construction uses the exists gterm proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsRealisesNeOne.lean#L448-L472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsRealisesNeOne.lean#L448-L472

import Mathlib
import Definitions.hex_31.hex_c0.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_EpsilonConsistencyFiniteOrder
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocExtProper
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DelGlob
variable {Ω : Type} [Field Ω]
attribute [instance] GTerm.fld GTerm.nf GTerm.alg GTerm.cl GTerm.algK GTerm.tow
open GlobalTheory.DelGlob.Inh
variable {L : Type} [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω]
variable {k : Type} [Field k] [NumberField k] [Algebra k Ω] [IsAlgClosure k Ω]

theorem GlobalTheory.DelGlob.Inh.exists_gterm_proper {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 k)} (h : IsPlaceOver A v) (d : ℕ)
    (hd : 0 < d) (n : ℤ) : ∃ t : GTerm k Ω, Module.finrank k t.L = d ∧ t.χ ≠ 1 ∧ t.n = n := by sorry
