-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_8
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:06.575284+00:00
-- url     : https://prove2.me/submissions/b26f1c20-e0e9-4086-bc5d-6ac1f25180d5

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
    (gramCertificates 8).wLower = 3 / 5 := rfl
end Besicovitch
