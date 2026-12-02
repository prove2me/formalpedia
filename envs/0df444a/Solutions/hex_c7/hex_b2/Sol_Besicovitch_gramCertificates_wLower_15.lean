-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_15
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:12:26.20615+00:00
-- url     : https://prove2.me/submissions/e65c8d70-1f7a-458e-9739-3eaf3015571f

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
    (gramCertificates 15).wLower = 4 / 5 := rfl
end Besicovitch
