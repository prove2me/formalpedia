-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_25
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:09.673856+00:00
-- url     : https://prove2.me/submissions/2542434a-33e0-4ec8-9b1d-bfb6b702c45d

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
    (gramCertificates 25).wLower = 9 / 10 := rfl
end Besicovitch
