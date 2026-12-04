-- Prove2me | Theorems.hex_2b.hex_1e.Thm_P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_lift_number_genus_f8f6ed6e0bc3
-- name    : P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_lift_number_genus_f8f6ed6e0bc3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:31.628329+00:00
-- url     : https://prove2.me/theorems/2b1e0d89-13b9-5752-8bc6-a6370525b458
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  gluing mass of lift number genus f8f6ed6e0bc3: P2 M Formalism Main Notions Bridge Lemma  gluing mass of lift number genus f8f6ed6e0bc3
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  gluing mass of lift number genus f8f6ed6e0bc3 construction uses the P2 M Formalism Main Notions Bridge Lemma  gluing mass of lift number genus f8f6ed6e0bc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfLiftNumberGenus.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfLiftNumberGenus.lean#L12-L16

import Definitions.hex_05.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_AutomorphismsOfLiftTransitivity
import Definitions.hex_ef.hex_02.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_MassLowerBoundOfMassFormula
import Definitions.hex_b9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfLiftNumberGenus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_lift_number_genus_f8f6ed6e0bc3 (D : D7) (u : D.what₂.Word) (hL : LiftsConjugateUnderStabilizer D u) (h4 : GluingNumber D u)
    (h5 : OrthLatticesOneGenus D u) : WordRowsGluing D u := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«gluing_mass_of_lift_number_genus» := P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_lift_number_genus_f8f6ed6e0bc3
