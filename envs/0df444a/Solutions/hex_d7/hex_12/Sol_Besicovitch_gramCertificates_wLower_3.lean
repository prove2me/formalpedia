-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:10:09.0883+00:00
-- url     : https://prove2.me/submissions/c8019b67-6000-451b-822b-615250678272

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
    (gramCertificates 3).wLower = 7 / 10 := rfl
end Besicovitch
