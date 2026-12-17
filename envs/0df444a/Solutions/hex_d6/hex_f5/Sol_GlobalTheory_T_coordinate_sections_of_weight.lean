-- Prove2me | solution 1 for GlobalTheory.T.coordinate_sections_of_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:42:58.094428+00:00
-- url     : https://prove2.me/submissions/0b2dcbdc-c5f0-4add-a111-906e8a6e6f69

import Mathlib
import Definitions.hex_cc.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoordinateSectionsOfWeight
import Definitions.hex_9c.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordAtConstMulIff
import Definitions.hex_59.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoordinateSectionsOfWeightStatement
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_b3.hex_10.Thm_GlobalTheory_ShFam_Descent_BM_evR
import Theorems.hex_7d.hex_60.Thm_GlobalTheory_ShFam_ValCoord_coordAt_val_iff
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : Model Xo c β) (F : Type) [Field F] [NumberField F] (e : F ≃+* c.F) (Y : FlagCpt Z e) (k : Type) [Field k] [Algebra c.F k] (P : FrPt Xo c k) (ex : Ix Dw → ℤ), ex none = 0 → ∀ f ∈ GlobalTheory.AllWt.secZ Xo c ex, ∀ a : k, CoordAt Y P (fun z => -ex (some z)) (Y.val f) a ↔ Carried Y P ∧ a = evR Xo c f P := by
  first | exact @GlobalTheory.ShFam.ValCoord.coordAt_val_iff | exact GlobalTheory.ShFam.ValCoord.coordAt_val_iff | (intros; apply GlobalTheory.ShFam.ValCoord.coordAt_val_iff <;> assumption)
end _root_.GlobalTheory.T
