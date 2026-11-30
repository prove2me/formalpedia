-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_fe_of_etale_64cca03b2ebd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:18:23.215194+00:00
-- url     : https://prove2.me/submissions/14e629ba-6641-4aa8-9c33-1c9f87faa6e3

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP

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
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {P A B C : Type} [CommRing P] [CommRing A] [CommRing B] [CommRing C]
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution {t : P →+* A} (ht : t.Etale) : t.FormallyEtale := by
  letI := t.toAlgebra
  haveI : Algebra.Etale P A := ht
  show Algebra.FormallyEtale P A
  infer_instance
end FubiniStudyChowHeightFormula₂.Adr
