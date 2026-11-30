-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.IsAdj.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:42:45.746624+00:00
-- url     : https://prove2.me/submissions/5830258e-3479-4e97-b7a7-0a37fa538004

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_06.hex_af.Def_Lemmata_ProductIdentities_ProdInvZpowMulOfProdZpowEqOne
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.BasicNotions.TH
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
variable (p q : ℕ)
variable {p q}
variable (p q)
open MvPolynomial
variable {p q r s : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ι : Pol p q r s →ₗ[ℂ] H)
variable {ι}
namespace Formalism.MainNotions.DIV.Inh
namespace IsAdj
theorem _root_.solution {T T' S S' : Module.End ℂ (Pol p q r s)} (h : IsAdj ι T T') (k : IsAdj ι S S') :
    IsAdj ι (T * S) (S' * T') := fun P Q => by
  show inner ℂ (ι (T (S P))) (ι Q) = inner ℂ (ι P) (ι (S' (T' Q)))
  rw [h, k]
end IsAdj
end Formalism.MainNotions.DIV.Inh
