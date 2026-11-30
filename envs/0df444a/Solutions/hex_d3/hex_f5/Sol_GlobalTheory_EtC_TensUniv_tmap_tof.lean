-- Prove2me | solution 1 for GlobalTheory.EtC.TensUniv.tmap_tof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:47:16.28372+00:00
-- url     : https://prove2.me/submissions/81f45d72-c41f-4e4a-9f7d-7c0ab22db0af

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_dd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexPairingTensorUniversalPropertyStatement
import Definitions.hex_96.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TensUniv
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.TensUniv
theorem _root_.solution {I J I' J' : Cx R} (f : I ⟶ I') (g : J ⟶ J') (U : Scheme.{0}) {w : ℤ}
    (p : {p : ℤ × ℤ // p.1 + p.2 = w}) (a : Sec (I.X p.1.1) U) (b : Sec (J.X p.1.2) U) :
    tmap f g U w (tof p a b) = tof p (Sec.map (f.f p.1.1) a) (Sec.map (g.f p.1.2) b) := by
  unfold tmap tof
  rw [DirectSum.lmap_of]
  rfl
end GlobalTheory.EtC.TensUniv
