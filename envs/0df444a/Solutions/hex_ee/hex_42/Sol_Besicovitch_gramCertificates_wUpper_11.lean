-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_11
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:52.196332+00:00
-- url     : https://prove2.me/submissions/ed198b7f-af02-4e3b-9b34-80e95555c59a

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
    (gramCertificates 11).wUpper = 9 / 10 := rfl
end Besicovitch
