-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_15
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:12:25.720161+00:00
-- url     : https://prove2.me/submissions/3306eb22-9c4f-42c8-9365-c0919723f313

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
    (gramCertificates 15).pUpper = 7 / 10 := rfl
end Besicovitch
