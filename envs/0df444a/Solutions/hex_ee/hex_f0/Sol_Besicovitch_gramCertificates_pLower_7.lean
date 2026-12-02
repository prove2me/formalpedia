-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_7
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:10:45.434149+00:00
-- url     : https://prove2.me/submissions/7da11989-7822-4bb7-8b59-d137536d15a2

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
    (gramCertificates 7).pLower = 1 / 2 := rfl
end Besicovitch
