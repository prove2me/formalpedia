-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_24
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:01.765896+00:00
-- url     : https://prove2.me/submissions/f6c14e29-1c56-4e61-897b-b91fb097bb33

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    (gramCertificates 24).pUpper = 9 / 10 := rfl
end Besicovitch
