-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:10:06.206579+00:00
-- url     : https://prove2.me/submissions/2a438811-697d-40f0-90c3-209802c13a0c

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
    (gramCertificates 3).pLower = 967 / 2500 := rfl
end Besicovitch
