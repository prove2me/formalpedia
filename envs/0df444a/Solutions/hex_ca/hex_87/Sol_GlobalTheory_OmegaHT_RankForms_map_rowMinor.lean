-- Prove2me | solution 1 for GlobalTheory.OmegaHT.RankForms.map_rowMinor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:51:45.314651+00:00
-- url     : https://prove2.me/submissions/7bd7d219-ab7f-487e-b265-a658eedad8fa

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_e4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelNonvanishingWeights
import Definitions.hex_bc.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBasisStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.OmegaHT
open GlobalTheory GlobalTheory.OmegaHT GlobalTheory.OmegaHT.RankForms
open GlobalTheory.Cartier GlobalTheory.VB
open GlobalTheory.TrueGeo.SmallSec (fnMap)
namespace GlobalTheory.OmegaHT.RankForms
theorem _root_.solution {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') {g n : ℕ} (η : Fin n → Fin g → A)
    (K : Fin g → Fin n) : φ (rowMinor η K) = rowMinor (fun j i => φ (η j i)) K := by
  unfold rowMinor
  rw [RingHom.map_det]
  rfl
end GlobalTheory.OmegaHT.RankForms
