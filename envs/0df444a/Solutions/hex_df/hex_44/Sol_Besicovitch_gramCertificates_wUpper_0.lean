-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:09:22.39885+00:00
-- url     : https://prove2.me/submissions/d1e437e1-40f5-4c24-8bf7-85f97ddfbb4f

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
    (gramCertificates 0).wUpper = 1 / 2 := rfl
end Besicovitch
