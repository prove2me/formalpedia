-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:09:21.840149+00:00
-- url     : https://prove2.me/submissions/c14ade6d-324d-4925-a56d-1926922f65b8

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
    (gramCertificates 0).wLower = 967 / 2500 := rfl
end Besicovitch
