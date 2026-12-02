-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_11
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:47.237162+00:00
-- url     : https://prove2.me/submissions/a07a3995-d128-4e91-85a6-bc7c773956dd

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
    (gramCertificates 11).wLower = 4 / 5 := rfl
end Besicovitch
