-- Prove2me | Theorems.hex_47.hex_47.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_ext_sup_span
-- name    : Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.ext_sup_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:18:50.654382+00:00
-- url     : https://prove2.me/theorems/47472115-f0aa-5094-b35a-b23193e1e4bd
-- title:
--   Ext Inv Mu: ext sup span
-- statement:
--   The Ext Inv Mu construction uses the ext sup span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/OperatorNormFibers/PExtInvMuA.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/OperatorNormFibers/PExtInvMuA.lean#L80-L85

import Definitions.hex_f4.hex_12.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_StExtInv
import Definitions.hex_5b.hex_de.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuA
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
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  (K' : Type) [Field K'] [NumberField K'] [StarRing K'] [Algebra K K']

theorem Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.ext_sup_span (A : HLat K) (P : Submodule (𝓞 K) A.V) (x : A.V) :
    ext K' A (P ⊔ Submodule.span (𝓞 K) {x}) =
      ext K' A P ⊔ Submodule.span (𝓞 K') {e1 K' A x} := by sorry
