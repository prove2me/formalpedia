-- Prove2me | Theorems.hex_0a.hex_ca.Thm_QuantumChannel_CPTP_traceOutThird_toFun
-- name    : QuantumChannel.CPTP.traceOutThird_toFun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:56:34.211398+00:00
-- url     : https://prove2.me/theorems/0acad074-3274-57bc-8968-7e299014490e
-- title:
--   CPTP: trace Out Third to Fun
-- statement:
--   Action of the CPTP-bundled third-factor partial trace.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/PartialTraceThirdCPTP.lean#L139-L143
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/PartialTraceThirdCPTP.lean#L139-L143

import Definitions.hex_98.hex_ad.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceCPTP
import Definitions.hex_56.hex_f5.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceThirdCPTP
set_option autoImplicit true
open QuantumChannel
open QuantumState TensorProduct
universe u
variable {ℋ₁ ℋ₂ ℋ₃ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Qudit ℋ₃]

theorem QuantumChannel.CPTP.traceOutThird_toFun
    (ρ : L (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃))) :
    (CPTP.traceOutThird ℋ₁ ℋ₂ ℋ₃).toFun ρ =
      QuantumChannel.traceOutThird ρ := by sorry

attribute [defeq] QuantumChannel.CPTP.traceOutThird_toFun
