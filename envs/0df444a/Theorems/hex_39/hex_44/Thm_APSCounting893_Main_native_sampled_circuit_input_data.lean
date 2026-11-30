-- Prove2me | Theorems.hex_39.hex_44.Thm_APSCounting893_Main_native_sampled_circuit_input_data
-- name    : APSCounting893.Main.native_sampled_circuit_input_data
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:31:10.829762+00:00
-- url     : https://prove2.me/theorems/39445d45-5a03-4b83-ad38-6b096a581523
-- title:
--   Polynomial-time decoding of actual circuit and signed sample data
-- statement:
--   There is one total ordinary polynomial-time decoder $D$ for a circuit encoding followed by an encoded list of signed integers. For every valid rational circuit $C$ and integer list $(z_1,\ldots,z_m)$, it satisfies
--   $$D(\operatorname{encode}(C)\,\Vert\,\operatorname{encode}(z_1,\ldots,z_m))=
--   \bigl((\operatorname{raw}(C),\operatorname{encode}(C)),((\operatorname{sign}z_i,|z_i|))_{i=1}^m\bigr).$$
--
--   The output retains the exact original circuit byte string, as well as the raw circuit data and signed magnitudes of every sampled integer. This supplies uniform circuit-coefficient queries and sampled scalar queries from the source's actual sampled input encoding. Invalid encodings receive the total decoder's default outputs.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Section 3.4, printed p. 15, binary circuit and scalar input length; Sections 6.1–6.3, sampled projection, direction and separating-form coefficients and resultant coefficient access. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is the ordinary finite-encoding parser for those inputs, using the mission-specified circuit and signed-integer encodings.

import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.native_sampled_circuit_input_data :
    ∃ data : Word → (RawCircuit × Word) × List (Bool × ℕ),
      ComputableTidilyInPolyTime data encBits
        (encPair (encPair encRawCircuit encBits) (encList (encPair encBool encNat))) ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ),
        ValidCircuit .rational C →
        data (C.encode++encodeList encodeInt xs)=
          ((C.raw,C.encode),xs.map (fun z=>(decide (z<0),z.natAbs))) := by sorry
