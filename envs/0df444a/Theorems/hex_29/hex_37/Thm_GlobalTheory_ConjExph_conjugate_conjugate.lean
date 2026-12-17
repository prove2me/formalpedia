-- Prove2me | Theorems.hex_29.hex_37.Thm_GlobalTheory_ConjExph_conjugate_conjugate
-- name    : GlobalTheory.ConjExph.conjugate_conjugate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:08:29.243148+00:00
-- url     : https://prove2.me/theorems/29371e90-f710-5c5c-a126-3a2347362fb3
-- title:
--   Conj Exph: conjugate conjugate
-- statement:
--   The Conj Exph construction uses the conjugate conjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqConjugateOfIsConjMap.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqConjugateOfIsConjMap.lean#L33-L34

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_b5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOfFrameNormConj
import Definitions.hex_2a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqConjugateOfIsConjMap
import Theorems.hex_25.hex_8c.Thm_GlobalTheory_CMLattice_conjugate_conjugate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjExph
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ConjExph.conjugate_conjugate (σ : F →+* ℂ) : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate σ) = σ := by sorry
