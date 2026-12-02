-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_23
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:46.182201+00:00
-- url     : https://prove2.me/submissions/c0e9dd1f-4c8c-4f57-9a3a-7f521962c92a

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
    (gramCertificates 23).pUpper = 4 / 5 := rfl
end Besicovitch
