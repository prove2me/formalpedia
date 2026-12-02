-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:10:37.878808+00:00
-- url     : https://prove2.me/submissions/8d9e9efe-571d-47df-8d3f-aabff54f41c2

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
    (gramCertificates 6).pLower = 967 / 2500 := rfl
end Besicovitch
