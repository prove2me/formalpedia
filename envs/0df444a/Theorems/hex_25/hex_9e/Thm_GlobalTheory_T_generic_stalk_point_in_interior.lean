-- Prove2me | Theorems.hex_25.hex_9e.Thm_GlobalTheory_T_generic_stalk_point_in_interior
-- name    : GlobalTheory.T.generic_stalk_point_in_interior
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T05:37:37.178481+00:00
-- url     : https://prove2.me/theorems/259ee21c-9bcf-56b1-bf62-190b1541455a
-- title:
--   T: generic stalk point in interior
-- statement:
--   The T construction uses the generic stalk point in interior property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GenericStalkPointInInteriorStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GenericStalkPointInInteriorStatement.lean#L9-L10

import Mathlib
import Definitions.hex_4d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericStalkPointInInterior
import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_0a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericStalkPointInInteriorStatement
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.generic_stalk_point_in_interior : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Z : GMod Xo c) (z : Z.X) (p : PrimeSpectrum (Z.X.presheaf.stalk z)), p.asIdeal = ⊥ → Z.X.fromSpecStalk z p ∈ Set.range Z.j := by sorry
