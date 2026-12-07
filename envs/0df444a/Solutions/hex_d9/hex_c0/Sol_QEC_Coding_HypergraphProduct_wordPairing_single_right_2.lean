-- Prove2me | solution 2 for QEC.Coding.HypergraphProduct.wordPairing_single_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:51:47.514174+00:00
-- url     : https://prove2.me/submissions/7c49e4a9-2325-4fb8-b1b8-43da355a7511

import Definitions.hex_cb.hex_4e.Def_QEC_Coding_HypergraphProduct_Distance_LowerBound
import Definitions.hex_f3.hex_32.Def_QEC_Coding_HypergraphProduct_Locality
import Definitions.hex_b0.hex_8d.Def_QEC_Coding_HypergraphProduct_Distance_Witness
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HypergraphProduct
universe u v
theorem solution
    {F : Type v} {A : Type u}
    [Field F] [Fintype F] [Fintype A] [DecidableEq A]
    (x : Word F A) (a : A) :
    wordPairing x (Pi.single a 1) = x a := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
