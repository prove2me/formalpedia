-- Prove2me | Theorems.hex_08.hex_04.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_nPl_ext
-- name    : Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.nPl_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:36:09.819053+00:00
-- url     : https://prove2.me/theorems/08045cbb-8402-59fa-ac90-daa191f48e32
-- title:
--   Ext Inv Mu: n Pl ext
-- statement:
--   The Ext Inv Mu construction uses the n Pl ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/OperatorNormFibers/PExtInvMuB.lean#L59-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/OperatorNormFibers/PExtInvMuB.lean#L59-L64

import Definitions.hex_5b.hex_de.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuA
import Definitions.hex_e2.hex_1b.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.ExtensionFiltration Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Geo.ExtensionFiltration.ExtInvSk
variable (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']

theorem Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.nPl_ext [IsTotallyComplex K] [IsTotallyComplex K'] : nPl K' = finrank K K' * nPl K := by sorry
