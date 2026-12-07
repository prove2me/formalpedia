-- Prove2me | Theorems.hex_35.hex_4c.Thm_GlobalTheory_CompanionTheory_TiCusp_longWeyl_mul_apply
-- name    : GlobalTheory.CompanionTheory.TiCusp.longWeyl_mul_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:55:19.079485+00:00
-- url     : https://prove2.me/theorems/354c2f16-a9e5-5b1f-8718-0bd1971f1e39
-- title:
--   Ti Cusp: long Weyl mul apply
-- statement:
--   The Ti Cusp construction uses the long Weyl mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalCompTransposeInv.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalCompTransposeInv.lean#L45-L47

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_75.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInverseLocal
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalCompTransposeInv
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiCusp
variable {r s : ℕ} {R : Type*} [CommRing R]

theorem GlobalTheory.CompanionTheory.TiCusp.longWeyl_mul_apply (M : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    (((w3 : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) * M) i j = M (Fin.rev i) j := by sorry
