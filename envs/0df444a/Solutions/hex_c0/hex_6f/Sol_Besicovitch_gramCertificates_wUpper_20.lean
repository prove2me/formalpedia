-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_20
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:20.793163+00:00
-- url     : https://prove2.me/submissions/85cca8ed-4762-4a92-ad6e-a85d4880aa3e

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
    (gramCertificates 20).wUpper = 1 := rfl
end Besicovitch
