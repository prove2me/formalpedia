-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_21
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:31.76499+00:00
-- url     : https://prove2.me/submissions/34cd0b46-c349-4302-9c69-db059723f8f9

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
    (gramCertificates 21).pLower = 3 / 4 := rfl
end Besicovitch
