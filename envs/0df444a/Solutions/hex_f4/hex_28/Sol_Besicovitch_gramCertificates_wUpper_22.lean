-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_22
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:42.595593+00:00
-- url     : https://prove2.me/submissions/98b982e0-0339-41f6-9da2-eb4fb26e9c03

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
    (gramCertificates 22).wUpper = 9 / 10 := rfl
end Besicovitch
