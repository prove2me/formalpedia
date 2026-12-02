-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_28
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:51.053026+00:00
-- url     : https://prove2.me/submissions/d30664c8-979a-4d45-bc1b-13137e41f272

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
    (gramCertificates 28).wUpper = 7 / 10 := rfl
end Besicovitch
