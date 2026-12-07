-- Prove2me | Theorems.hex_2a.hex_22.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TrBasic_conj_cen
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.TrBasic.conj_cen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:52.553481+00:00
-- url     : https://prove2.me/theorems/2a22d469-1db3-569e-9b59-59dceceaac75
-- title:
--   Tr Basic: conj cen
-- statement:
--   The Tr Basic construction uses the conj cen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerTransformProperties.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerTransformProperties.lean#L36-L42

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_75.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInverseLocal
import Definitions.hex_8f.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TrBasic

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.TrBasic.conj_cen {R : Type*} [CommRing R] (a : Rˣ) :
    w3 * ti (dg 1 (-1) 1 : GL (Fin 3) R) * ti (dg a a a) =
      dg a⁻¹ a⁻¹ a⁻¹ * (w3 * ti (dg 1 (-1) 1 : GL (Fin 3) R)) := by sorry
