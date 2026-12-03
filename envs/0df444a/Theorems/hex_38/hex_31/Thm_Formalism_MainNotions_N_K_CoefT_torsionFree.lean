-- Prove2me | Theorems.hex_38.hex_31.Thm_Formalism_MainNotions_N_K_CoefT_torsionFree
-- name    : Formalism.MainNotions.N.K.CoefT.torsionFree
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:41:02.633743+00:00
-- url     : https://prove2.me/theorems/383105ae-05ce-55fe-8a6f-12e95e61a557
-- title:
--   Coef T: torsion Free
-- statement:
--   The Coef T construction uses the torsion Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/H1MapMemLocallyConstant.lean#L160-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/H1MapMemLocallyConstant.lean#L160-L160

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_3e.hex_99.Def_Formalism_AdmissibleDesigns_H1MapMemLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Finset IsLocalRing Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.GaloisCohomology
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.CoefT
open Formalism.MainNotions.N.K.ShaT
variable (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]

theorem Formalism.MainNotions.N.K.CoefT.torsionFree : Module.IsTorsionFree ℤ_[l] O := by sorry
