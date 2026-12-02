-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_27
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:36.25625+00:00
-- url     : https://prove2.me/submissions/a04c804b-a19e-4f8f-b444-f1c5566400c2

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
    (gramCertificates 27).wUpper = 13 / 20 := rfl
end Besicovitch
