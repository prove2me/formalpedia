-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_14
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:12:23.546291+00:00
-- url     : https://prove2.me/submissions/e7ade9d2-ba9e-46f6-a6a6-d0df6038875d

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
    (gramCertificates 14).wUpper = 4 / 5 := rfl
end Besicovitch
