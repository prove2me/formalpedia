-- Prove2me | solution 1 for GlobalTheory.T.exists_regular_germ_representative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:06:02.225383+00:00
-- url     : https://prove2.me/submissions/55c906ff-7639-40ab-a8f0-2bcd96392e28

import Mathlib
import Definitions.hex_9d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRegularGermRepresentative
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_ae.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRegularGermRepresentativeStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_99.hex_25.Thm_GlobalTheory_GermSpread_exists_isRegularFn_germ_eq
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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} (Z : GMod Xo c) (z : Z.X) (a : Z.X.presheaf.stalk z), a ≠ 0 → ∃ (U : Z.X.Opens) (hz : z ∈ U) (f : Γ(Z.X, U)), (Z.X.presheaf.germ U z hz).hom f = a ∧ IsRegularFn f := by
  first | exact @GlobalTheory.GermSpread.exists_isRegularFn_germ_eq | exact GlobalTheory.GermSpread.exists_isRegularFn_germ_eq | (intros; apply GlobalTheory.GermSpread.exists_isRegularFn_germ_eq <;> assumption)
end _root_.GlobalTheory.T
