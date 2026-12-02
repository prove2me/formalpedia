-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_15
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:12:28.980421+00:00
-- url     : https://prove2.me/submissions/3a0a5691-dcf3-4603-8464-7b6ec4516f2e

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
    (gramCertificates 15).wUpper = 9 / 10 := rfl
end Besicovitch
