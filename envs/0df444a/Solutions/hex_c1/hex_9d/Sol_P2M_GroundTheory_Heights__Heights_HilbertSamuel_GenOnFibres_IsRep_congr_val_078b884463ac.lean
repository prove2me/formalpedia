-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_congr_val_078b884463ac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:19:28.858803+00:00
-- url     : https://prove2.me/submissions/0bcc1cfd-886a-4173-b5ff-4fdaaef0159d

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (S : Type) [CommRing S]
variable {y S}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
namespace IsRep
theorem _root_.solution {T : Submonoid (MRingOver S ι)} {x : LocalizedModule T (MRingOver S ι ⧸ idealOver y S)}
    {c : ∀ k, ι k} {s s' : Ω} {a : K → ℤ} (h : IsRep y S T x c s a) (hs : s = s') : IsRep y S T x c s' a :=
  hs ▸ h
end IsRep
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
