-- Prove2me | Theorems.hex_26.hex_c4.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_card_fiber
-- name    : Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.card_fiber
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:49:29.650392+00:00
-- url     : https://prove2.me/theorems/26c42f39-52fb-5718-a498-5cb3f5191307
-- title:
--   Ext Inv Mu: card fiber
-- statement:
--   The Ext Inv Mu construction uses the card fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/OperatorNormFibers/PExtInvMuB.lean#L17-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/OperatorNormFibers/PExtInvMuB.lean#L17-L46

import Definitions.hex_5b.hex_de.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuA
import Definitions.hex_e2.hex_1b.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Classical

theorem Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.card_fiber [IsTotallyComplex K] (v : InfinitePlace K) :
    (Finset.univ.filter fun v' : InfinitePlace K' => v'.comap (algebraMap K K') = v).card =
      finrank K K' := by sorry
