-- Prove2me | solution 1 for GlobalTheory.T.keepsRegular_compatible_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:53:04.478809+00:00
-- url     : https://prove2.me/submissions/b68b43ed-3825-45f4-baf3-1f5409267e2e

import Mathlib
import Definitions.hex_2b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KeepsRegularCompatibleMap
import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_be.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KeepsRegularCompatibleMapStatement
import Theorems.hex_0b.hex_a5.Thm_GlobalTheory_TorRef_keepsRegular_of_comp_j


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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (X Z : GMod Xo c) (π : Z.X ⟶ X.X) (DX : GlobalTheory.EffCartierData X.X), Z.j ≫ π = X.j → DX.KeepsRegular π := by
  first | exact @GlobalTheory.TorRef.keepsRegular_of_comp_j | exact GlobalTheory.TorRef.keepsRegular_of_comp_j | (intros; apply GlobalTheory.TorRef.keepsRegular_of_comp_j <;> assumption)
end _root_.GlobalTheory.T
