-- Prove2me | solution 2 for Formalism.L2.Col.mem_qbK
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:09:57.300862+00:00
-- url     : https://prove2.me/submissions/802d4064-fb1e-4f55-8567-4db37b4a296f

import Definitions.hex_29.hex_41.Def_Formalism_LocalToGlobal_Columns_TwQCmp
import Definitions.hex_bc.hex_d8.Def_Formalism_LocalToGlobal_Columns_TwQThetaOpen
import Definitions.hex_44.hex_92.Def_Formalism_LocalToGlobal_Columns_TwQGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
local notation "Kv" => v.adicCompletion F
local notation "Ov" => v.adicCompletionIntegers F
theorem solution {c : Kv} {k : GL (Fin n) Kv} : k ∈ qbK c ↔ qbInt (k : Matrix (Fin n) (Fin n) Kv) ∧
    qbInt ((k⁻¹ : GL (Fin n) Kv) : Matrix (Fin n) (Fin n) Kv) ∧ qbDiv c ((k : Matrix (Fin n) (Fin n) Kv) - 1) := by 
  exact Iff.rfl
