-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:10:42.299811+00:00
-- url     : https://prove2.me/submissions/4902246e-4842-4831-a89a-6b8ef2cf8121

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
    (gramCertificates 6).wUpper = 1 := rfl
end Besicovitch
