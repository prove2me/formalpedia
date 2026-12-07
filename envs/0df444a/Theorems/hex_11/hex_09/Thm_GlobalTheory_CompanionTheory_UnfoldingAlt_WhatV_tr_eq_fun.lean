-- Prove2me | Theorems.hex_11.hex_09.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_WhatV_tr_eq_fun
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.WhatV.tr_eq_fun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:27:54.125123+00:00
-- url     : https://prove2.me/theorems/110986b0-7e3e-5e8f-a573-be5666f3a318
-- title:
--   What V: tr eq fun
-- statement:
--   The What V construction uses the tr eq fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSpaceTransposeInverse.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSpaceTransposeInverse.lean#L19-L21

import Mathlib
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchSmoothCompTransposeInvStatement
import Definitions.hex_b5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionCompTransposeInvStatement
import Definitions.hex_5b.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenSubgroupTransposeInvCompatStatement
import Definitions.hex_f4.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL3AdelicDecayStatement
import Definitions.hex_e2.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformPropertiesStatement
import Definitions.hex_78.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInvPropertiesStatement
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_04.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSpaceTransposeInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.WhatV

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.WhatV.tr_eq_fun (W : G3 → ℂ) :
    tr W = fun g : G3 => W ((w3 * ti (dia dl3)) * ti g) := by sorry
