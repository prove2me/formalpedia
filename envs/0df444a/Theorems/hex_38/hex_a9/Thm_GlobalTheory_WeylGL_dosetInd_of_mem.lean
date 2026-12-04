-- Prove2me | Theorems.hex_38.hex_a9.Thm_GlobalTheory_WeylGL_dosetInd_of_mem
-- name    : GlobalTheory.WeylGL.dosetInd_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T13:57:31.138202+00:00
-- url     : https://prove2.me/theorems/38a936f9-49a6-50e2-9b33-253c158bb727
-- title:
--   Weyl GL: doset Ind of mem
-- statement:
--   The Weyl GL construction uses the doset Ind of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalHeckeValuesSameParameters.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalHeckeValuesSameParameters.lean#L19-L20

import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsMulMinusculeTopTermStatement
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
import Theorems.hex_a2.hex_8f.Thm_Formalism_UG_P_dosetInd_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.WeylGL
variable {G : Type} [Group G] {K : Subgroup G}

theorem GlobalTheory.WeylGL.dosetInd_of_mem {g x : G} (h : ∃ a ∈ K, ∃ b ∈ K, x = a * g * b) : dosetInd ℂ K g x = 1 := by sorry
