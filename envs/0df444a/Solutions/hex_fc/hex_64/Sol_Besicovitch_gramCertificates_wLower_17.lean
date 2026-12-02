-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_17
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:12:50.769666+00:00
-- url     : https://prove2.me/submissions/ecc7e2ca-c558-4485-baca-fc608a649c4e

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
    (gramCertificates 17).wLower = 7 / 10 := rfl
end Besicovitch
