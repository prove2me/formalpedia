-- Prove2me | Theorems.hex_32.hex_21.Thm_GlobalTheory_valued_natCast_le_of_mem_asIdeal
-- name    : GlobalTheory.valued_natCast_le_of_mem_asIdeal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:53:38.67358+00:00
-- url     : https://prove2.me/theorems/3221d74f-f7b8-582b-ade2-fef9554e0e6b
-- title:
--   Global Theory: valued nat Cast le of mem as Ideal
-- statement:
--   The Global Theory construction uses the valued nat Cast le of mem as Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameHeckeCharTrivialOnFiniteUnitsCongOne.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameHeckeCharTrivialOnFiniteUnitsCongOne.lean#L14-L21

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_da.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIdeleExistsLocalApproxStatement
import Definitions.hex_50.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdelesStatement
import Definitions.hex_ee.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquivStatement
import Definitions.hex_66.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximatingStatement
import Definitions.hex_99.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameHeckeCharTrivialOnFiniteUnitsCongOne
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory

theorem GlobalTheory.valued_natCast_le_of_mem_asIdeal {L : Type} [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L)) (m : ℕ)
    (hm : (m : 𝓞 L) ∈ P.asIdeal) : Valued.v ((m : P.adicCompletion L)) ≤ WithZero.exp (-1 : ℤ) := by sorry
