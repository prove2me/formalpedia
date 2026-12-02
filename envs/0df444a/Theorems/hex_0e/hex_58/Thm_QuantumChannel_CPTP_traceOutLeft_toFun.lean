-- Prove2me | Theorems.hex_0e.hex_58.Thm_QuantumChannel_CPTP_traceOutLeft_toFun
-- name    : QuantumChannel.CPTP.traceOutLeft_toFun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:53:09.387307+00:00
-- url     : https://prove2.me/theorems/0e58541f-80c6-57f3-a7cf-4cabf4985bd5
-- title:
--   CPTP: trace Out Left to Fun
-- statement:
--   Action of the CPTP-bundled left partial trace.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/PartialTraceCPTP.lean#L117-L120
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/PartialTraceCPTP.lean#L117-L120

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_98.hex_ad.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceCPTP
set_option autoImplicit true
open QuantumChannel
open QuantumState TensorProduct
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]

theorem QuantumChannel.CPTP.traceOutLeft_toFun (ρ : L (ℋ₁ ⊗[ℂ] ℋ₂)) :
    (CPTP.traceOutLeft ℋ₁ ℋ₂).toFun ρ =
      QuantumChannel.traceOutLeft ρ := by sorry

attribute [defeq] QuantumChannel.CPTP.traceOutLeft_toFun
