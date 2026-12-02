-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_9
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:11.727311+00:00
-- url     : https://prove2.me/submissions/367930cb-4d02-46c1-97e2-70a171226b4a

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
    (gramCertificates 9).pUpper = 3 / 5 := rfl
end Besicovitch
