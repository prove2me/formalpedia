-- Prove2me | solution 1 for GlobalTheory.T.quasiCompact_quasiSeparated_over_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:46:18.482835+00:00
-- url     : https://prove2.me/submissions/aaeb1024-4a33-4bee-a4ad-c9e31519e1d0

import Mathlib
import Definitions.hex_fd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuasiCompactQuasiSeparatedOverBase
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_95.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuasiCompactQuasiSeparatedOverBaseStatement
import Theorems.hex_3b.hex_94.Thm_GlobalTheory_GModMap_quasiCompact_quasiSeparated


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (X Z : GMod Xo c) (π : Z.X ⟶ X.X), π ≫ X.s = Z.s → QuasiCompact π ∧ QuasiSeparated π := by
  first | exact @GlobalTheory.GModMap.quasiCompact_quasiSeparated | exact GlobalTheory.GModMap.quasiCompact_quasiSeparated | (intros; apply GlobalTheory.GModMap.quasiCompact_quasiSeparated <;> assumption)
end _root_.GlobalTheory.T
